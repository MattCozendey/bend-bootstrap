import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./board_text.bend as Bt
import ./lets.bend as L
import ./board_case.bend as Ca
import ./reads.bend as Re
import ./gives.bend as Gi

# The two statements that run the most code, on the board of ./board_case.bend
# ============================================================================

# the lane 3 before its first pass
def Cleared() -> Ca.Xs():
  L.Puts([L.Known{G.J(), 4}, L.Known{G.Stage(), 1}], Ca.Before(3n))

# Reads, for 5 more turns of the loop
def reads.last() -> Re.Out(Re.Loop(), 1n, 3n, Ca.Words(), 5n, Cleared(), Ca.Memory()):
  Re.reads()(Cleared())(Ca.Memory())(Ca.Two())(3n)(True{})(7)(Ca.Words())(5n)({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))((({==}, ({==}, {==})), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))))({==})(Ca.shown())

# the lane 0 marks its entries 1 and 2
def Given() -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Bt.Marked(2n, 1n, Ca.Memory(), Ca.Two(), 0n), Ca.Memory())

def marks.first() -> Gi.Ends(G.Group.slice(G.Given()), Ca.After(0n), Given(), Ca.Memory(), 0n, 1n, 2n):
  Gi.marks()(Ca.After(0n))(Ca.Memory())(Ca.Two())(0n)(True{})(7)(Ca.Words())(1n)(Given())({==})({==})({==})({==})(Ca.knows.after(0n, {==}))(Ca.read(0n, {==}))({==})(Ca.shown())({==})

# they were not 1 before, and are now
def given.now() -> Bt.Slot.is(Given(), Ca.Two(), 0n, 67n, 1) & Bt.Slot.is(Given(), Ca.Two(), 0n, 69n, 1) & Bt.Slot.is(Ca.Memory(), Ca.Two(), 0n, 67n, 0) & Bt.Slot.is(Given(), Ca.Two(), 0n, 71n, 0):
  ({==}, ({==}, ({==}, {==})))
