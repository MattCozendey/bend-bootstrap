# A lane at its call beside, when another lane has the offer
# ===========================================================
#
# The last entry of such a lane is no entry of S: its phase is 5, and its frame is the one under which the call beside goes on (gs), as the lane found it when it came there first (Beside of ../../Machine/group.bend: Root.put, and
# Park or Leave). N.Root.parks and N.Lane.leaves of ./lanes_now.bend say so of the words that are saved (Waits.at, Waits.words). Waiting is the same for the variables, as J.Tracks of ./lanes_jumps.bend for a lane at another place.
# The first lane is so when it is back at its place, before its jump comes again, and a lane that said that it leaves is so when the result is there. THE JUMP comes to Beside once more, which walks down to the same frame.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J

# es: the offers before the last entry; id: the record of the last one; gs: the frames that it watches. m: the memory of now
def Waiting(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      +p = Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))
      Gc.And(Gc.And(Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), S.Vars.has(vs, G.On(), 1)), Gc.And(S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), Gc.And(S.Vars.has(vs, G.Fc(), Gr.U(1n+p)), Gc.And(S.Vars.has(vs, G.Ripe(), Gr.U(1n+p)), S.Vars.has(vs, G.Join(), 1))))),
        Gc.And(Hp.Ex(U32, w => Gc.And({Me.Read(v, 1, J.Root(s, p)) == Some{w} : Maybe<&2, U32>}, Gc.And(S.Vars.has(vs, G.Watch(), w), S.Vars.has(vs, G.Phase(), 5)))),
          Gc.And(Nw.Waits.at(v, two, own, es, id), Gc.And(Nw.Room.now(m, s, 1n+p), Gc.And(S.Watched.at(S.Watched.own(own, False{}, List.append(&2, S.Frames(), S.Watched.entries(es, Nil{}), [gs])), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)),
            Gc.And(S.Space.at(n, v, s), Lw.Words(m, n, ms, v, 1, 0n)))))))
