# The turn goes to a function
# ===========================
#
# Hopped: the word under the machine d is that of an operation that goes to a function: by its number (jump_one 63, jump_two 64) or by a word (goto_one 66), with the words in variables. The operations with no such word (jump 62, goto 65) never go to a call: each call has its frame as the last word. Such a turn stores only in the buffer 0 (./lanes_hopped_still.bend)

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S

# c: the variable Code, the low 8 bits of the word
def Goes(+c: U32) -> Data:
  Gc.Alt({U32.and(c, 127) == 63 : U32}, Gc.Alt({U32.and(c, 127) == 64 : U32}, {U32.and(c, 127) == 66 : U32}))

def Hopped(d: S.Cpu, +v: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{+pc, _, _, _, _}:
      Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, Goes(U32.and(k, 255))))
