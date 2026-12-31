import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./board_text.bend as Bt
import ./banks_case.bend as Bc
import ./width_text.bend as T
import ./width.bend as W

# Five lanes that the host started, of which four take part
# =========================================================

# 64 slices of 288 words, and 64 counts
def Size() -> U32:
  18496

def fits() -> T.Fits(5n, Size(), 1n, Bc.M1()):
  ({==}, ({==}, ({==}, {==})))

# and the others know that there are four, and that there is room
def four() -> {T.Wide(5n) == 4n : Nat} & {T.Wide(1n) == 1n : Nat} & {T.Wide(1000n) == 64n : Nat} & Bt.Vars.has(T.Began(5n, Size()), G.Vars(), 4) & Bt.Vars.has(T.Began(5n, Size()), G.On(), 1):
  ({==}, ({==}, ({==}, ({==}, {==}))))

# the lane 4 changes nothing, in a loop of 3 turns at most
def last() -> {T.Alone(G.Group.shader(), T.Vars(5n, Size()), 3n, 4, Bc.M1()) == Some{Me.St{T.Began(5n, Size()), Bc.M1()}} : Maybe<&2, Me.St>}:
  W.rests()(5n)(Size())(1n)(Bc.M1())(4n)(3n)({==})({==})(fits())
