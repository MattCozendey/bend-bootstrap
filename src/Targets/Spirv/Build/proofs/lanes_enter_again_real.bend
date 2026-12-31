# A lane gets its memory for the next work: a state that there is
# ===============================================================
#
# The state of ./lanes_enter_real.bend, whose first lane has no cell. Its memory ends where a piece of no page at the address 6291456 does.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_jumps_real.bend as Jr
import ./lanes_note_real.bend as Nre
import ./lanes_enter.bend as E
import ./lanes_again.bend as Ag
import ./lanes_enter_real.bend as Er
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_quiet.bend as Eq

def K() -> Nat:
  U32.to_nat(65536)

def Lo() -> U32:
  6291456

def Rel() -> U32:
  384

def ended() -> St.There(Ag.Ended(Lo(), 0), Er.Buffers()):
  ((512, ({==}, {==})), Unit{})

# LEMMA: all premises of `again` hold for this state
def premises() -> Gc.And(St.There(Ag.Ended(Lo(), 0), Er.Buffers()), Gc.And(St.There(Ea.Wrote(Jr.Start(), Rel()), St.After(Ag.Ended(Lo(), 0), Er.Buffers())), Gc.And(J.Stands(0n, Er.Cells(), Jr.Start(), Er.Buffers()), Gc.And(Lw.Words(S.Cells.mem(Er.Cells()), Er.Names(), Nre.Marks(), Er.Buffers(), 1, 0n),
  S.Space.at(Er.Names(), Ea.Begun(Jr.Start(), Lo(), 0, Rel(), Er.Buffers()), Ea.Blank(Jr.Start(), K())))))):
  (ended(), (((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), Unit{})))))))))))), (Er.stands(), (Er.memory(), Er.space()))))

# the record at the word 40 is before the first watched frame of this lane, so Enter leaves its word 9
def quiet() -> Ep.Quiet(Er.Buffers(), 8n, 4n, Jr.Start(), 40n, False{}):
  Eq.quiet(Er.Buffers(), 8n, 4n, Jr.Start(), 40n, False{}, {==}, {==}, {==}, Inl{{==}}, {==})
