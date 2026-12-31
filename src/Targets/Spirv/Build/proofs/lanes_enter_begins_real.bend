# The first work of a lane in an epoch, from the word of the pieces: a state that there is
# ========================================================================================
#
# The state of ./lanes_enter_first_real.bend. The pieces start at the page 33 and are of the class 3, 8 pages each; the lane is 1, in the epoch 0.

import Base
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_state.bend as S
import ./lanes_fresh_code.bend as Fc
import ./lanes_jumps_real.bend as Jr
import ./lanes_note_real.bend as Nre
import ./lanes_enter_real.bend as Er
import ./lanes_enter_first_real.bend as Fr
import ./lanes_enter_numbers.bend as En
import ./lanes_enter_begins.bend as Eb
import ./lanes_enter_join.bend as Ej
import ../../Machine/impl.bend as Ma

def Vars() -> List<&2, U32>:
  Jr.Vars([Le.Known{G.Me(), 1}, Le.Known{G.Lo(), 2162688}, Le.Known{G.Piece(), 8}, Le.Known{G.Rel(), 384}])

def blank() -> Fc.Blank(Er.Names(), Er.Buffers(), Nt.Wd.num{0n}):
  ((0, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), ((0, (0, ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))), (({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), ({==}, ({==}, ({==}, ({==}, {==})))))))

# LEMMA: `new` with all its premises
def new() -> Eb.Newly(Er.Names(), Nre.Marks(), 0n, 33, 3, Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], Nt.Wd.num{0n}, Vars(), Er.Buffers(), 8n, 0):
  Eb.new(Er.Names(), Nre.Marks(), 0n, 33, 3, Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], Nt.Wd.num{0n}, Vars(), Er.Buffers(), 8n, 1, 0, 0, Er.Pages(), ({==}, {==}), Inr{Inr{Inr{{==}}}}, {==}, {==}, {==}, ({==}, ({==}, ({==}, Unit{}))), {==}, {==}, {==}, blank(), {==}, Er.wide(), {==}, Fr.fine(), Er.memory(), {==})

# Enter
# -----

def Entering() -> List<&2, U32>:
  Jr.Vars([Le.Known{G.Me(), 1}, Le.Known{G.Lo(), 2162688}, Le.Known{G.Piece(), 8}, Le.Known{G.Rel(), 384}, Le.Known{Ma.Two(), 8}, Le.Known{G.T(), 320}, Le.Known{G.On(), 1}])

# LEMMA: `new` of ./lanes_enter_join.bend with all its premises: the lane 1 takes the offer whose record is at the word 40
def enters() -> Ej.Newly(Er.Names(), Nre.Marks(), 8n, 4n, 0n, 33, 3, 40n, Er.Offer(), Nil{}, Entering(), Er.Buffers(), Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], Nt.Wd.num{0n}, 0, Nre.Ptr(32n), Er.At()):
  Ej.new(Er.Names(), Nre.Marks(), 0n, 33, 3, Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], Nt.Wd.num{0n}, Entering(), Er.Buffers(), 8n, 4n, 1, 0, 0, Er.Pages(), 40n, Er.Offer(), Nil{}, 256, Er.Hi(Nre.Ptr(32n)), Nre.Ptr(32n), Er.At(),
    ({==}, {==}), ({==}, {==}), Inr{Inr{Inr{{==}}}}, {==}, {==}, ({==}, ({==}, ({==}, ({==}, Unit{})))), {==}, {==}, {==}, blank(), {==}, Er.wide(), {==}, Fr.fine(), Er.memory(), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ((({==}, Unit{}), ({==}, {==})), {==}))))))), Er.shown())
