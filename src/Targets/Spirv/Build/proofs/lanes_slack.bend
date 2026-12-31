# lanes: the slack of an old space at the end of the greatest memory
# ==================================================================
#
# Freeze of ../../Machine/group.bend adds the slack to the end o of the old space with 32 bits, for the registers to and full. In the last 8 pages of 4 GB the sum goes past 32 bits, and the word is small. The collector
# (Gather.code of ../../../../Compiler/Runtime/lanes.bend) asks of these words only whether the old space ends before them, top < word, and yes says that nothing has to move. Until it sets both words anew the old space
# does not end before o. So such a word never says yes: a collection comes sooner, and asks for its memory itself.

import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_clean_code.bend as Cc

def ge.lt(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Equal.sym(Bool, True{}, False{}, h)
    case GT{}:
      Equal.sym(Bool, True{}, False{}, h)

# the word that Freeze writes is before o, when the sum goes past 32 bits
def small(+o: U32, +h: {H.carry(Cc.Slack8(), o) == True{} : Bool}) -> {U32.is_lt(U32.add(o, Cc.Slack8()), o) == True{} : Bool}:
  %Gr.comm(Cc.Slack8(), o) : {U32.is_lt(_, o) == True{} : Bool}
  ge.lt(U32.cmp(U32.add(Cc.Slack8(), o), o), Equal.trans(Bool, U32.is_ge(U32.add(Cc.Slack8(), o), o), Bool.not(H.carry(Cc.Slack8(), o)), False{}, Su.over(Cc.Slack8(), o), (%Equal.sym(Bool, H.carry(Cc.Slack8(), o), True{}, h) : {Bool.not(_) == False{} : Bool}; {==})))

# LAW: a word that went past 32 bits never says that the old space, which ends at t, has room
def no.room(+o: U32, +t: U32, +h: {H.carry(Cc.Slack8(), o) == True{} : Bool}, +le: {U32.is_le(o, t) == True{} : Bool}) -> {U32.is_lt(t, U32.add(o, Cc.Slack8())) == False{} : Bool}:
  No.lt.not(U32.add(o, Cc.Slack8()), t, No.lt.le.trans(U32.add(o, Cc.Slack8()), o, t, small(o, h), le))
