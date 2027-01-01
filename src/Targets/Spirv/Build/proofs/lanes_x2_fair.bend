# The answers of a free driver since the last call
# ================================================
#
# A driver that is free gives each page that there is room for. So the run of Rt.done does not end for want of memory. To say so, the state has to know that each answer since the last call was such a one. It is not enough to say that there was none: the first module may ask for pages
# behind its last call, the host answers, and then the module of many lanes goes on from there (Wait.start of ../../Machine/group.bend puts the word 1, and the dispatch goes on to its end).
#
#   Since   from the start of the call c there is a way of the first lane to where it is now, and each answer on it gave what was asked for (Wy.Gives)
#   Over    the same, when a says that the program is at its last call, and no other lane works

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_unasked.bend as Qu
import ./lanes_ways.bend as Wy

def Words() -> Data:
  List<&2, Nt.Wd>

# d, v0: the start of the call. e, w: the end of the way. u: the view of the first lane now. The host may have written words since then that no turn reads
def Since(+free: Bool, +most: U32, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +bs: Mm.Buffers) -> Data:
  +two = {N.Prog.two(g) : Nat}
  Gc.Alt({free == False{} : Bool}, Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(S.Cpu, d => Hp.Ex(Mm.Buffers, v0 => Hp.Ex(Tr.Acts(), as => Hp.Ex(N.Halfs(), hs => Hp.Ex(S.Cpu, e => Hp.Ex(Mm.Buffers, w => Hp.Ex(Mm.Buffers, u =>
    Gc.And(Gc.And(Ca.Home(g, fx, v0), Ca.At(g, fx, s, c, m, x, d, v0)), Gc.And(Gc.And(Tr.Track(as, two, d, v0, e, w, hs), Gc.And(Sy.Hosted(as, False{}, 0n, two, d, v0), Gc.And(Wy.Single(as), Wy.Gives(as, most, two, d, v0)))),
      Gc.And(S.View.of(bs, 0n, two, u), Gc.And(S.Cpu.saved(e, u), Qu.Rides(two, w, u)))))))))))))))

def Over(a: S.All, +free: Bool, +most: U32, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +bs: Mm.Buffers) -> Data:
  match a:
    case S.All{Con{S.Task{None{}, _, S.Point.call{Ss.Call.done{+v}}, _}, _}, _, _}:
      Since(free, most, g, fx, s, Ss.Call.done{v}, bs)
    case _:
      Unit
