# An offer that nobody needs any more: a state that there is
# ==========================================================
#
# What the lane of ./lanes_note_real.bend sees when it works for the record at the word 1000, and the task that offered it has written 1 into the word 9 of this record.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_note_real.bend as Nre
import ./lanes_enter_drops.bend as Ed

def Id() -> Nat:
  U32.to_nat(1000)

def Buffers() -> Mm.Buffers:
  St.After([St.Store{0, J.Link.word(8n, 17), 1}, St.Store{1, U32.add(Ls.At(Id()), 9), 1}], Nre.Buffers())

# LEMMA: what `drops` asks of the words
def seen() -> Ed.Seen(Buffers(), 8n, Id(), False{}, 1, 8192):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def quit() -> S.Link.is(Ed.Quit(Buffers(), 8n), 8n, 17, 5):
  Ed.quit.five(Buffers(), 8n, {==})
