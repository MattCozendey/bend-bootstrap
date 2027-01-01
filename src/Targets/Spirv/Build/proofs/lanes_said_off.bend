# The halves of a record that no task reads
# ========================================
#
# For ./lanes_said_clear.bend and the files behind it: as Half.unread and Recs.harmless of ./lanes_rest.bend, but the halves 2 and 3 may say any word.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_rest.bend as Re

def Half.off(+i: U32) -> Data:
  Gc.Alt(Re.Half.unread(i), Gc.Alt({i == 2 : U32}, {i == 3 : U32}))

# what a task that has a record of ids may see in rs: nothing, or a half that it does not read
def Recs.off(rs: Re.Recs(), +ids: Re.Nats()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, _}, rest}:
      Gc.And(Gc.Alt({S.Nats.has(ids, id) == False{} : Bool}, Half.off(i)), Recs.off(rest, ids))

# the first lane owes a word: so it is not on its way back (Silent.back of ./lanes_now.bend)
def Pays(+two: Nat, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Link.is(u, two, G.At.echo(), a), {U32.is_eq(a, 0) == False{} : Bool}))
